(* BSIM7_2533.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7070888137672 ops=21242194 p=8 *)
Lemma bsim_2533_00 : halts (TM_from_str "1RB1LF_1LC1RC_0RE0LD_1LA1RB_0LB1RE_1LG0LA_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21242210). vm_cast_no_check (eq_refl (Some true)). Qed.
