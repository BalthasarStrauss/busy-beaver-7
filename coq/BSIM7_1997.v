(* BSIM7_1997.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47967791597766 ops=28804917 p=12 *)
Lemma bsim_1997_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE---_0RA1LF_1RG1RB_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28804933). vm_cast_no_check (eq_refl (Some true)). Qed.
