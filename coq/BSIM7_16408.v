(* BSIM7_16408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84581477709 ops=21683218 p=12 *)
Lemma bsim_16408_00 : halts (TM_from_str "1RB1LE_1LC1RA_1RE1LD_0LB0RE_1LF0RC_---0LG_0LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21683234). vm_cast_no_check (eq_refl (Some true)). Qed.
