(* BSIM7_7714.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101720512416451 ops=28731074 p=12 *)
Lemma bsim_7714_00 : halts (TM_from_str "1RB1LB_0RC0LE_1LD0RG_1RA0LB_1LF0RD_0LD0LF_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28731090). vm_cast_no_check (eq_refl (Some true)). Qed.
