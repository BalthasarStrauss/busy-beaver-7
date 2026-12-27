(* BSIM7_7931.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7931) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203363423900625 ops=34285778 p=10 *)
Lemma bsim_7931_00 : halts (TM_from_str "1RB1LA_0RC0RF_0LD---_1LE0LE_1LA0LD_1LD1RG_0RF1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34285794). vm_cast_no_check (eq_refl (Some true)). Qed.
