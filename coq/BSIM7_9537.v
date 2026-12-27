(* BSIM7_9537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571978222105 ops=42645273 p=12 *)
Lemma bsim_9537_00 : halts (TM_from_str "1RB1LC_1LC1LE_1RE0LD_1LC1LD_---1RF_0RA1RG_0RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42645289). vm_cast_no_check (eq_refl (Some true)). Qed.
