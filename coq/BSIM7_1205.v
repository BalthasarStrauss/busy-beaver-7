(* BSIM7_1205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25318702210817 ops=21225871 p=12 *)
Lemma bsim_1205_00 : halts (TM_from_str "1RB0RA_0LC0LF_1LD1LC_0LE1LD_1RA0LG_---0RE_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21225887). vm_cast_no_check (eq_refl (Some true)). Qed.
