(* BSIM7_6992.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6992) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112207034480 ops=28892817 p=12 *)
Lemma bsim_6992_00 : halts (TM_from_str "1RB1LD_1RC1RA_1RD1RB_0LE0RF_0LA1LF_0RG1LE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28892833). vm_cast_no_check (eq_refl (Some true)). Qed.
