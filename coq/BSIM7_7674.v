(* BSIM7_7674.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7674) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39954488192508 ops=27582564 p=10 *)
Lemma bsim_7674_00 : halts (TM_from_str "1RB0LD_1RC1RE_1RD---_1LA1LD_1RB0RF_1LE1RG_0RF1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27582580). vm_cast_no_check (eq_refl (Some true)). Qed.
