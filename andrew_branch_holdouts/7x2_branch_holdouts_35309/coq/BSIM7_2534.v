(* BSIM7_2534.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2534) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11349387097496 ops=17232473 p=12 *)
Lemma bsim_2534_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE1RA_1LG0LF_0LC---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17232489). vm_cast_no_check (eq_refl (Some true)). Qed.
