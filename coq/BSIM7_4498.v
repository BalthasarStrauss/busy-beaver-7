(* BSIM7_4498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45227859639541 ops=34534258 p=8 *)
Lemma bsim_4498_00 : halts (TM_from_str "1RB1LC_0LA0LD_1LA0LA_0RA1RE_0RF1RG_---1RG_0RB1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34534274). vm_cast_no_check (eq_refl (Some true)). Qed.
