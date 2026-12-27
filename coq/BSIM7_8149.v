(* BSIM7_8149.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89139825318128 ops=36705188 p=10 *)
Lemma bsim_8149_00 : halts (TM_from_str "1RB1LG_0RC1RA_1RD0RA_1LE1RF_0LB0LD_1RA---_1LE0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36705204). vm_cast_no_check (eq_refl (Some true)). Qed.
