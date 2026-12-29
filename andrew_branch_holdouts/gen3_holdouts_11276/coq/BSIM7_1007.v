(* BSIM7_1007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813056494 ops=54157993 p=12 *)
Lemma bsim_1007_00 : halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54158009). vm_cast_no_check (eq_refl (Some true)). Qed.
