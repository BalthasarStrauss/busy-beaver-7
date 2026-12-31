(* BSIM7_18579.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35260095284 ops=23630863 p=12 *)
Lemma bsim_18579_00 : halts (TM_from_str "1RB0LD_0RC0RE_1RD0RB_1LE0RA_1LF1LA_0LG---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23630879). vm_cast_no_check (eq_refl (Some true)). Qed.
