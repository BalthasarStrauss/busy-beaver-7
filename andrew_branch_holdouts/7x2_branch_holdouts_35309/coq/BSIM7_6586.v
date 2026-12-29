(* BSIM7_6586.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1430301348201830 ops=124398793 p=12 *)
Lemma bsim_6586_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_0LG1LE_1LC---_0LA0RE_0RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 124398809). vm_cast_no_check (eq_refl (Some true)). Qed.
