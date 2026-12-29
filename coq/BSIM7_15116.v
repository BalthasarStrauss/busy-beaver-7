(* BSIM7_15116.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=468863043238 ops=21169716 p=8 *)
Lemma bsim_15116_00 : halts (TM_from_str "1RB0LG_0LC1RG_---0RD_1LE0LA_1LF1LC_0RA0LD_1RA0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21169732). vm_cast_no_check (eq_refl (Some true)). Qed.
