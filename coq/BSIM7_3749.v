(* BSIM7_3749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31535767646988 ops=31184774 p=12 *)
Lemma bsim_3749_00 : halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_1LC0LA_0LG0LF_1LA1RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31184790). vm_cast_no_check (eq_refl (Some true)). Qed.
