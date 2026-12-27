(* BSIM7_3608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163706537000402 ops=39517140 p=12 *)
Lemma bsim_3608_00 : halts (TM_from_str "1RB1LF_1RC0RE_0RD---_1RE1RG_1LA0RF_1RA1LD_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39517156). vm_cast_no_check (eq_refl (Some true)). Qed.
