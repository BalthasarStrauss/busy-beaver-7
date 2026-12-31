(* BSIM7_16741.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137864040314 ops=22209082 p=12 *)
Lemma bsim_16741_00 : halts (TM_from_str "1RB1RC_0RC1RD_0RD1RF_1LD0LE_0LA1LC_1LG0RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22209098). vm_cast_no_check (eq_refl (Some true)). Qed.
