(* BSIM7_17120.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25216632231605 ops=23763620 p=12 *)
Lemma bsim_17120_00 : halts (TM_from_str "1RB1RC_1LA1RG_0RE1LD_0LC0LD_1RF1LA_0RA1RE_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23763636). vm_cast_no_check (eq_refl (Some true)). Qed.
