(* BSIM7_4209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746916488 ops=48019554 p=12 *)
Lemma bsim_4209_00 : halts (TM_from_str "1RB---_1LC1RF_1RD1LC_0LG1RE_1RD1LF_0RD0LE_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
