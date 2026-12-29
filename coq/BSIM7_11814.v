(* BSIM7_11814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10704078967933 ops=26278943 p=12 *)
Lemma bsim_11814_00 : halts (TM_from_str "1RB0LE_1RC0RA_1RD1RE_0LA---_1LA0RF_1LD0RG_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26278959). vm_cast_no_check (eq_refl (Some true)). Qed.
