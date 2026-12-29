(* BSIM7_14190.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14190) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79448816719013 ops=24392619 p=12 *)
Lemma bsim_14190_00 : halts (TM_from_str "1RB1LC_1LA0RF_1RD0LE_1LA1LE_1RG0LD_1RB0RF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24392635). vm_cast_no_check (eq_refl (Some true)). Qed.
