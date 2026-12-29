(* BSIM7_13298.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17627096420314 ops=20939721 p=12 *)
Lemma bsim_13298_00 : halts (TM_from_str "1RB1LF_0RC0RA_1LD0LD_1LE---_0LG0LF_0LB1LG_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20939737). vm_cast_no_check (eq_refl (Some true)). Qed.
