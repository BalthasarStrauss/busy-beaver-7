(* BSIM7_18457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6007431952292 ops=23336155 p=10 *)
Lemma bsim_18457_00 : halts (TM_from_str "1RB0LE_1RC0RA_1RD1RA_1LA0LG_0RB0LF_---0LD_1LD1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23336171). vm_cast_no_check (eq_refl (Some true)). Qed.
