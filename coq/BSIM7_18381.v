(* BSIM7_18381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23766868807767 ops=23038378 p=10 *)
Lemma bsim_18381_00 : halts (TM_from_str "1RB1LC_0LC1RD_0LG0LD_0LE1RG_1LF1RA_1LA---_1LA0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23038394). vm_cast_no_check (eq_refl (Some true)). Qed.
