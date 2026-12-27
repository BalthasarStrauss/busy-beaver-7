(* BSIM7_8820.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70937415266618 ops=40701524 p=7 *)
Lemma bsim_8820_00 : halts (TM_from_str "1RB---_0RC1LD_0RD1RE_1RE0LG_1LF1RF_1RA0LD_1RA0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40701540). vm_cast_no_check (eq_refl (Some true)). Qed.
