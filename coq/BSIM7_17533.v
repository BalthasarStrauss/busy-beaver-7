(* BSIM7_17533.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134730825856725 ops=20760785 p=12 *)
Lemma bsim_17533_00 : halts (TM_from_str "1RB0LA_0RC---_1LD0LA_1RD1RE_0RF1RG_0LG1RF_1LC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.
