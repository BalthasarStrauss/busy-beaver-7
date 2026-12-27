(* BSIM7_2073.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2073) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107186280861262 ops=29657577 p=12 *)
Lemma bsim_2073_00 : halts (TM_from_str "1RB0LD_0LC0RB_0RA0RD_1LE1RG_1RE1LF_1LA0LE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29657593). vm_cast_no_check (eq_refl (Some true)). Qed.
