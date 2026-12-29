(* BSIM7_6789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1447169673145 ops=206787033 p=4 *)
Lemma bsim_6789_00 : halts (TM_from_str "1RB1LF_1RC---_0LD0RE_0LA1LD_1RD0RE_1LG1LE_1LC1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 206787049). vm_cast_no_check (eq_refl (Some true)). Qed.
