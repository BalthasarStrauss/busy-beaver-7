(* BSIM7_3308.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3308) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79988867802666 ops=37999618 p=10 *)
Lemma bsim_3308_00 : halts (TM_from_str "1RB1RE_1RC0RD_1LD1LC_1RA0LC_1RF0RA_1RG0RA_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37999634). vm_cast_no_check (eq_refl (Some true)). Qed.
