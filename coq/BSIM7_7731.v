(* BSIM7_7731.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145619651163 ops=29194090 p=12 *)
Lemma bsim_7731_00 : halts (TM_from_str "1RB0LD_1LC0RF_0LE1RA_1LG1LB_1LF0LA_1RB0RF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29194106). vm_cast_no_check (eq_refl (Some true)). Qed.
