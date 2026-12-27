(* BSIM7_10719.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1115992985706 ops=44894222 p=8 *)
Lemma bsim_10719_00 : halts (TM_from_str "1RB0RF_0RC0RA_1LD1RG_1LE0LE_1LA0LD_0RE0LD_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44894238). vm_cast_no_check (eq_refl (Some true)). Qed.
