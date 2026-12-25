(* BSIM7_1163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3671771336890 ops=20865221 p=12 *)
Lemma bsim_1163_00 : halts (TM_from_str "1RB0LC_0RC---_1RD0RC_0LE0LF_1RC1LD_0LG0RA_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20865237). vm_cast_no_check (eq_refl (Some true)). Qed.
