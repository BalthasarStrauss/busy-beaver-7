(* BSIM7_7300.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7300) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21569179513912 ops=31396312 p=12 *)
Lemma bsim_7300_00 : halts (TM_from_str "1RB1RG_1LC---_1LF1LD_1RE0LC_1RF0LD_1RA1RE_0RE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31396328). vm_cast_no_check (eq_refl (Some true)). Qed.
