(* BSIM7_10046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203143806205941 ops=43740792 p=12 *)
Lemma bsim_10046_00 : halts (TM_from_str "1RB1LA_0LC1RE_1LE1RD_0RC0RD_1LF0RG_0LA1LE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
