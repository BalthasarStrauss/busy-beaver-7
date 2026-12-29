(* BSIM7_4206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746910916 ops=48019554 p=12 *)
Lemma bsim_4206_00 : halts (TM_from_str "1RB---_1LC1RD_1RD1LC_0RF0LE_1RF1LD_0LG1RE_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
