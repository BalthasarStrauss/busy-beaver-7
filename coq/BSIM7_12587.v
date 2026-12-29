(* BSIM7_12587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56958314087904 ops=40757812 p=12 *)
Lemma bsim_12587_00 : halts (TM_from_str "1RB1LA_1LA0LC_0LF1LD_1RE1LG_0RC0RE_1LB---_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40757828). vm_cast_no_check (eq_refl (Some true)). Qed.
