(* BSIM7_9744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142974592673027 ops=42773206 p=7 *)
Lemma bsim_9744_00 : halts (TM_from_str "1RB---_1LC0RB_0LE0LD_1LB1LF_1RA0RD_0LG0RE_0LA0RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 42773222). vm_cast_no_check (eq_refl (Some true)). Qed.
