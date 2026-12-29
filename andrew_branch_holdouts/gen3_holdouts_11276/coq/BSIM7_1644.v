(* BSIM7_1644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17397627100 ops=264749682 p=12 *)
Lemma bsim_1644_00 : halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 264749698). vm_cast_no_check (eq_refl (Some true)). Qed.
