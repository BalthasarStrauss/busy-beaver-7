(* BSIM7_7028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1034045593884 ops=245685140 p=6 *)
Lemma bsim_7028_00 : halts (TM_from_str "1RB0LA_1LC1RD_0RE1LA_1RA0RC_1LD0RF_0RG1RG_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 245685156). vm_cast_no_check (eq_refl (Some true)). Qed.
