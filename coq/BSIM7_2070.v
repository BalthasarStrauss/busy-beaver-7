(* BSIM7_2070.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2070) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=168380103327875 ops=29630681 p=12 *)
Lemma bsim_2070_00 : halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_1RB1RD_1RF1RB_1LD0LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29630697). vm_cast_no_check (eq_refl (Some true)). Qed.
