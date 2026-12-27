(* BSIM7_4860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57062040890690 ops=32997961 p=12 *)
Lemma bsim_4860_00 : halts (TM_from_str "1RB1RE_0RC0RE_1LD0RF_1LB0LD_0RC0LC_1LG0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32997977). vm_cast_no_check (eq_refl (Some true)). Qed.
