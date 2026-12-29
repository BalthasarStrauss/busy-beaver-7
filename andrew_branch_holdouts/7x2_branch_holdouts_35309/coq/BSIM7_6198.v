(* BSIM7_6198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=500274665540524 ops=96474321 p=12 *)
Lemma bsim_6198_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0LD_---0RA_1LF1LG_0LA0RA_0LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96474337). vm_cast_no_check (eq_refl (Some true)). Qed.
