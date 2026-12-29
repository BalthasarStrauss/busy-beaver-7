(* BSIM7_1624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17397627099 ops=264749682 p=12 *)
Lemma bsim_1624_00 : halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RG0LF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 264749698). vm_cast_no_check (eq_refl (Some true)). Qed.
