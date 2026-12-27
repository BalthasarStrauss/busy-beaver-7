(* BSIM7_5536.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5536) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84581469873 ops=21683218 p=12 *)
Lemma bsim_5536_00 : halts (TM_from_str "1RB1LE_1LC1RA_1RE1LD_0LB0RE_1LF0RC_---0LG_0LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21683234). vm_cast_no_check (eq_refl (Some true)). Qed.
