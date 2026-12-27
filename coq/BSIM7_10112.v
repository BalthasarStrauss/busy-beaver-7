(* BSIM7_10112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93899619517162 ops=28194092 p=12 *)
Lemma bsim_10112_00 : halts (TM_from_str "1RB0LA_1LB0RC_1RD1LA_0RE1RD_1LE1RF_1RA1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28194108). vm_cast_no_check (eq_refl (Some true)). Qed.
