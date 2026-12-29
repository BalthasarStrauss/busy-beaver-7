(* BSIM7_6956.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6956) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1169718541890 ops=230696163 p=6 *)
Lemma bsim_6956_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE0LC_0LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 230696179). vm_cast_no_check (eq_refl (Some true)). Qed.
