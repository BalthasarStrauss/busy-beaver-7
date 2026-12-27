(* BSIM7_4203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8489308254736 ops=26234986 p=4 *)
Lemma bsim_4203_00 : halts (TM_from_str "1RB---_1LC1RG_0LD0LB_1LE1LB_1RF0RC_1LE0RE_0LG0RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 26235002). vm_cast_no_check (eq_refl (Some true)). Qed.
