(* BSIM7_10481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39066065187 ops=44700735 p=6 *)
Lemma bsim_10481_00 : halts (TM_from_str "1RB0LD_1RC0LA_1LB0RE_1RA1LE_1LF0RB_1RD1LG_---1RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44700751). vm_cast_no_check (eq_refl (Some true)). Qed.
