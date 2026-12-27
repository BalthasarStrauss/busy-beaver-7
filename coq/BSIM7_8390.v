(* BSIM7_8390.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129246291455837 ops=39445122 p=12 *)
Lemma bsim_8390_00 : halts (TM_from_str "1RB1LE_1RC0RE_0RD1LG_1RE1LF_1RF0LE_1LA1RG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39445138). vm_cast_no_check (eq_refl (Some true)). Qed.
