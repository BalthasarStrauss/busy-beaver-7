(* BSIM7_6048.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6048) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=166553105090187 ops=37274929 p=12 *)
Lemma bsim_6048_00 : halts (TM_from_str "1RB0RA_1RC0LB_1RD1RG_1RE1RG_0RF0LA_0LG0RE_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37274945). vm_cast_no_check (eq_refl (Some true)). Qed.
