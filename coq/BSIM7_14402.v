(* BSIM7_14402.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68619562058766 ops=20253082 p=12 *)
Lemma bsim_14402_00 : halts (TM_from_str "1RB---_1LC1LF_1RD0RD_1LE0RC_1LF0RE_0LG0LA_1LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20253098). vm_cast_no_check (eq_refl (Some true)). Qed.
