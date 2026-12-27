(* BSIM7_7493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29630077728606 ops=23138894 p=12 *)
Lemma bsim_7493_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LD0RE_0LE1RE_1LA0LE_1RG---_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23138910). vm_cast_no_check (eq_refl (Some true)). Qed.
