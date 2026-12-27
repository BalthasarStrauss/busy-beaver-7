(* BSIM7_10891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36265120170846 ops=45905501 p=6 *)
Lemma bsim_10891_00 : halts (TM_from_str "1RB1RE_1LC0LB_0RD1LB_0LD0RE_1LF1RD_1RA1RG_---0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45905517). vm_cast_no_check (eq_refl (Some true)). Qed.
