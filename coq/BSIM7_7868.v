(* BSIM7_7868.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7868) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23032007800263 ops=32817047 p=4 *)
Lemma bsim_7868_00 : halts (TM_from_str "1RB1RE_0LC1RF_---1LD_1LE1LF_0RB0LD_1RG1LE_1LB0RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 32817063). vm_cast_no_check (eq_refl (Some true)). Qed.
