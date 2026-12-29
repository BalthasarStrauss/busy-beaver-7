(* BSIM7_13318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86523210240 ops=22478865 p=12 *)
Lemma bsim_13318_00 : halts (TM_from_str "1RB1RC_1LA---_1LE1RD_0RC1RG_0LF1LD_0LA0LG_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22478881). vm_cast_no_check (eq_refl (Some true)). Qed.
