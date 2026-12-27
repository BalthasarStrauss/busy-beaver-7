(* BSIM7_8982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118251887614 ops=41300309 p=12 *)
Lemma bsim_8982_00 : halts (TM_from_str "1RB0RF_1LC1RD_1RD1LC_1RB1RE_1RA1LF_1RG0LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41300325). vm_cast_no_check (eq_refl (Some true)). Qed.
