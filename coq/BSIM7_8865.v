(* BSIM7_8865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152387822720 ops=40837899 p=12 *)
Lemma bsim_8865_00 : halts (TM_from_str "1RB1LC_1RC---_1LA1LD_1RE1RG_0LE1LF_0LA0LD_0RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40837915). vm_cast_no_check (eq_refl (Some true)). Qed.
