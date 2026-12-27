(* BSIM7_3987.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3987) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=497233950876 ops=31855252 p=9 *)
Lemma bsim_3987_00 : halts (TM_from_str "1RB1RD_0LC0LD_1LA1RD_1LE1LF_---0RD_1LG0RF_1RA0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 31855268). vm_cast_no_check (eq_refl (Some true)). Qed.
