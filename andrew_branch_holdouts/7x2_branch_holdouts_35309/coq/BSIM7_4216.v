(* BSIM7_4216.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746908269 ops=48019554 p=12 *)
Lemma bsim_4216_00 : halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_1RF0LD_0RG1LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
