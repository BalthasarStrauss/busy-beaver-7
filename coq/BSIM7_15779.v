(* BSIM7_15779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101986779635474 ops=22066742 p=8 *)
Lemma bsim_15779_00 : halts (TM_from_str "1RB0LB_0RC0LC_1LD0RF_1LE1RG_0LA1LC_---1RG_0LE0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22066758). vm_cast_no_check (eq_refl (Some true)). Qed.
