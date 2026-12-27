(* BSIM7_7369.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7369) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43196634036 ops=21076229 p=12 *)
Lemma bsim_7369_00 : halts (TM_from_str "1RB0RD_0LC1RA_1RB1LC_0RG0RE_1LE1LF_1RD0RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076245). vm_cast_no_check (eq_refl (Some true)). Qed.
