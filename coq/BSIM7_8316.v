(* BSIM7_8316.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8316) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98990851972320 ops=39100623 p=12 *)
Lemma bsim_8316_00 : halts (TM_from_str "1RB1RD_1RC0RF_0LD1RE_0RE1LE_1LA0LE_1RA0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39100639). vm_cast_no_check (eq_refl (Some true)). Qed.
